// What the pages of results do: lists filled when they are opened, links to a part or a proof, the menu,
// and the statement of a cited result beside the reference, with its proof, as deep as the reader wants.
(function () {
  "use strict";
  function each(list, act) { Array.prototype.forEach.call(list, act); }

  // Some of what a page can show is in separate files, loaded when it is first needed: the Lean statements of a
  // chapter, the definitions of the glossary, the statements and the proofs of a chapter for the references.
  var files = {};
  function load(file) {
    if (!files[file]) {
      files[file] = fetch("./" + file).then(function (answer) {
        if (!answer.ok) throw new Error(file + ": " + answer.status);
        return answer.json();
      });
      files[file].catch(function () { delete files[file]; }); // the next time tries again
    }
    return files[file];
  }
  function filled(element) { element.dispatchEvent(new CustomEvent("filled", { bubbles: true })); } // for formulas.js
  function message(element, text) { // under an open list, in place of the last one
    var last = element.querySelector("p.loading");
    if (last) last.parentNode.removeChild(last);
    if (!text) return;
    last = document.createElement("p");
    last.className = "loading remark";
    last.textContent = text;
    element.appendChild(last);
  }
  function fill(list) {
    if (!list.open || list.getAttribute("data-filled")) return;
    list.setAttribute("data-filled", "yes");
    message(list, "Loading…");
    load(list.getAttribute("data-from")).then(function (found) {
      message(list, "");
      if (list.getAttribute("data-name")) list.insertAdjacentHTML("beforeend", found[list.getAttribute("data-name")]);
      else each(list.querySelectorAll("li[data-name]"), function (line) {
        line.insertAdjacentHTML("beforeend", found[line.getAttribute("data-name")]);
        if (line.querySelector(".decl_name a")) line.classList.add("shown"); // the declaration gives its name and its link
      });
      if (found.notation) list.querySelector("summary").insertAdjacentHTML("afterend", found.notation);
      filled(list);
    }).catch(function (error) { // the links remain
      list.removeAttribute("data-filled");
      message(list, "This could not be loaded. Close and open it to try again.");
      console.error(error);
    });
  }
  // `toggle` does not bubble: this also hears the lists of the boxes made below
  document.addEventListener("toggle", function (event) {
    if (event.target.matches("details[data-from]")) fill(event.target);
  }, true);
  each(document.querySelectorAll("details[data-from]"), fill); // open already when the reader comes back

  // The address of a proof (#7.5-proof) opens it. The browser goes to the line above the proof by itself.
  function decoded(text) {
    try { return decodeURIComponent(text); } catch (error) { return text; }
  }
  function openPlace() {
    var place = document.getElementById(decoded(window.location.hash.slice(1)));
    var line = place && /-proof$/.test(place.id) ? place.closest("dt") : null;
    if (line) line.nextElementSibling.querySelector("details.proof").open = true;
  }
  window.addEventListener("hashchange", openPlace);
  document.addEventListener("click", function (event) { // the same address again: `hashchange` says nothing
    var link = event.target.closest && event.target.closest("a.self");
    if (link && link.getAttribute("href") === window.location.hash) openPlace();
  });
  openPlace();
  var all = document.getElementById("all_proofs");
  if (all) all.addEventListener("click", function () {
    var open = all.getAttribute("aria-pressed") !== "true";
    each(document.querySelectorAll("article details.proof"), function (proof) { proof.open = open; });
    all.setAttribute("aria-pressed", String(open));
    all.textContent = open ? "Close all proofs" : "Open all proofs";
  });

  // A long proof is a list of steps, closed at first: this button opens them all, here and in the boxes.
  document.addEventListener("click", function (event) {
    var every = event.target.closest && event.target.closest("button.all_steps");
    if (!every) return;
    var open = every.textContent.indexOf("Open") === 0;
    each(every.closest("details.proof").querySelectorAll("details.step"), function (step) { step.open = open; });
    every.textContent = open ? "Close all steps" : "Open all steps";
  });

  // The menu marks the result being read; the header names this result when the menu is hidden. On a wide screen the
  // menu is at the side of the text until the reader hides it, for the next pages too; on a narrow one it opens over the page.
  var menu = document.querySelector("nav.menu"), button = document.getElementById("menu_button"), hide = document.getElementById("menu_hide");
  var toggle = document.getElementById("nav_toggle"), entries = [], marked = null;
  var main = document.querySelector("main"), here = document.querySelector("header .here"), root = document.documentElement;
  var narrow = window.matchMedia("(max-width: 1000px)"), wasNarrow = narrow.matches;
  function mark() {
    var now = null;
    entries.forEach(function (entry) {
      if (entry.result.getBoundingClientRect().top < 120) now = entry.link;
    });
    if (now !== marked) {
      if (marked) marked.removeAttribute("aria-current");
      marked = now;
      if (now) now.setAttribute("aria-current", "location");
      here.textContent = now ? now.querySelector("span").textContent : "";
    }
    if (!now || !menu.clientHeight) return; // the menu is hidden
    var top = now.offsetTop;
    if (top < menu.scrollTop + 60 || top + now.offsetHeight > menu.scrollTop + menu.clientHeight - 40) {
      menu.scrollTop = top - menu.clientHeight / 3;
    }
  }
  function sideHidden() { return root.getAttribute("data-menu") === "hidden"; } // set in the head of the page
  function tell() { button.setAttribute("aria-expanded", String(narrow.matches ? toggle.checked : !sideHidden())); }
  function showSide(shown) { // the text gets another width: what is being read stays in its place
    close(0);
    var room = main.getBoundingClientRect();
    var line = window.pageYOffset > 0 ? document.elementFromPoint((room.left + room.right) / 2, 120) : null;
    var top = line && line.getBoundingClientRect().top;
    if (shown) root.removeAttribute("data-menu");
    else root.setAttribute("data-menu", "hidden");
    if (line && main.contains(line)) window.scrollBy(0, line.getBoundingClientRect().top - top);
    tell();
    if (shown) mark();
  }
  function showMenu(open) { // over the page, which waits
    toggle.checked = open;
    main.inert = open;
    tell();
    if (open) {
      close(0);
      mark();
      (marked || menu.querySelector("a")).focus();
    }
  }
  if (menu) {
    each(menu.querySelectorAll("ol a"), function (link) {
      var address = link.getAttribute("href");
      var result = address.charAt(0) === "#" ? document.getElementById(address.slice(1)) : null;
      if (result) entries.push({ link: link, result: result });
    });
    menu.addEventListener("click", function (event) { if (event.target.closest("a")) showMenu(false); });
    tell();
    var choose = function (shown) { // on a wide screen: one button takes the place of the other
      showSide(shown);
      (shown ? hide : button).focus({ preventScroll: true });
      try { localStorage.setItem("kallenberg-menu", shown ? "shown" : "hidden"); } catch (error) { console.error(error); }
    };
    var leaveMenu = function () {
      showMenu(false);
      button.focus();
    };
    button.addEventListener("click", function () {
      if (narrow.matches) showMenu(!toggle.checked);
      else choose(true);
    });
    hide.addEventListener("click", function () {
      if (narrow.matches) leaveMenu();
      else choose(false);
    });
    document.getElementById("shade").addEventListener("click", leaveMenu);
    document.addEventListener("keydown", function (event) { if (event.key === "Escape" && toggle.checked) leaveMenu(); });
    window.addEventListener("resize", function () { // from one kind of screen to the other
      if (wasNarrow === narrow.matches) return;
      wasNarrow = narrow.matches;
      showMenu(false);
    });
    var search = document.querySelector("header input[name=q]"); // its list would be under the open menu
    if (search) search.addEventListener("focus", function () { if (toggle.checked) showMenu(false); });
  }
  if (entries.length) {
    var waiting = false, soon = function () {
      if (waiting) return;
      waiting = true;
      window.requestAnimationFrame(function () { waiting = false; mark(); });
    };
    window.addEventListener("scroll", soon, { passive: true });
    window.addEventListener("resize", soon);
    if (window.ResizeObserver) new ResizeObserver(soon).observe(main); // lists, formulas
    mark();
  }

  // The statement of a cited result in a box beside the reference: under the pointer or, on a touch screen, at a
  // first tap (a second one follows the link). The box holds the proof, whose own references open further boxes.
  // A box goes when the pointer leaves it, unless the reader has clicked in it.
  var pointer = window.matchMedia("(hover: hover)");
  var boxes = [], held = 0, asked = null, timer = 0; // boxes: { box, link }, each opened from the one before
  var quiet = false;
  function giveBack(link) { // the focus returns to the reference, without opening its box again
    quiet = true;
    link.focus({ preventScroll: true });
    quiet = false;
  }
  function numberOf(link) { return decoded(link.hash || link.getAttribute("href").replace(/^[^#]*/, "")).slice(1).split("-")[0]; }
  function chapterOf(number) { return number.charAt(0) === "A" ? "A" : number.split(".")[0]; }
  function levelOf(element) { // the place of the box that holds it, -1 for the page
    for (var i = boxes.length - 1; i >= 0; i--) if (boxes[i].box.contains(element)) return i;
    return -1;
  }
  function later(act, delay) {
    window.clearTimeout(timer);
    timer = window.setTimeout(act, delay);
  }
  function close(from) { // this box and those opened from it
    window.clearTimeout(timer);
    asked = null;
    while (boxes.length > from) {
      var last = boxes.pop();
      if (window.MathJax && window.MathJax.typesetClear) window.MathJax.typesetClear([last.box]);
      last.link.removeAttribute("aria-describedby");
      last.box.parentNode.removeChild(last.box);
    }
    held = Math.min(held, from);
  }
  function make(tag, css, text) {
    var element = document.createElement(tag);
    if (css) element.className = css;
    if (text) element.textContent = text;
    if (tag === "button") element.setAttribute("type", "button");
    return element;
  }
  function tools(link, level) { // the way from the first reference to this box, and a button to close it
    var line = make("p", "tools"), way = make("span", "way"), start = (boxes[0] ? boxes[0].link : link).closest("article.result");
    if (level > 0) {
      if (start && /^A?\d+\.\d+$/.test(start.id)) way.appendChild(back(start.id, 0));
      for (var i = 0; i < level; i++) way.appendChild(back(numberOf(boxes[i].link), i + 1));
      way.appendChild(make("span", "", numberOf(link)));
    }
    line.appendChild(way);
    var end = make("button", "close", "×");
    end.setAttribute("aria-label", "Close");
    end.addEventListener("click", function (event) {
      event.stopPropagation();
      close(level);
      giveBack(link);
    });
    line.appendChild(end);
    return line;
  }
  function back(number, level) {
    var step = make("button", "", number);
    step.setAttribute("aria-label", "Back to " + number);
    step.addEventListener("click", function (event) {
      event.stopPropagation();
      close(level);
    });
    return step;
  }
  function show(link) {
    var level = levelOf(link) + 1, number = numberOf(link);
    if (boxes[level] && boxes[level].link === link) return;
    close(level);
    asked = link;
    load("previews/" + chapterOf(number) + ".json").then(function (found) {
      if (asked !== link || !found[number]) return;
      var box = make("aside", "preview result");
      box.id = "preview-" + level;
      box.setAttribute("role", "dialog");
      box.setAttribute("aria-label", "Statement of " + number);
      box.innerHTML = found[number];
      box.insertBefore(tools(link, level), box.firstChild);
      document.body.appendChild(box);
      boxes.push({ box: box, link: link });
      if (!pointer.matches) held = boxes.length;
      asked = null;
      link.setAttribute("aria-describedby", box.id);
      place(box, link);
      filled(box);
    }).catch(function (error) { console.error(error); }); // the link remains
  }
  function place(box, link) { // on a narrow screen the style puts the box at the bottom
    var at = link.getBoundingClientRect(), under = window.innerHeight - at.bottom - 26, over = at.top - 80;
    var left = Math.max(8, Math.min(at.left, document.documentElement.clientWidth - box.offsetWidth - 8));
    var below = under >= Math.min(360, over);
    box.style.left = left + window.pageXOffset + "px";
    box.style.top = (below ? at.bottom + 6 : at.top - 6) + window.pageYOffset + "px";
    box.style.maxHeight = Math.max(160, below ? under : over) + "px";
    if (!below) box.className += " above";
  }
  function leave(level) { // the pointer or the keyboard is now at this level
    if (boxes.length > Math.max(level + 1, held) || asked) later(function () { close(Math.max(level + 1, held)); }, 300);
    else window.clearTimeout(timer);
  }
  document.addEventListener("mouseover", function (event) {
    if (!pointer.matches || !event.target.closest) return;
    var link = event.target.closest("a.ref, a.hit"), level = levelOf(event.target);
    if (!link || level + 1 < held) leave(level); // the reader is in a box: the rest of the page is quiet
    else if (boxes[level + 1] && boxes[level + 1].link === link) window.clearTimeout(timer);
    else later(function () { show(link); }, 300);
  });
  document.addEventListener("click", function (event) {
    if (!event.target.closest) return;
    var link = event.target.closest("a"), level = levelOf(event.target);
    if (link && link.matches("a.ref") && !pointer.matches && asked !== link && !(boxes[level + 1] && boxes[level + 1].link === link)) {
      event.preventDefault();
      show(link);
    } else if (link || level < 0) close(0);
    else held = Math.max(held, level + 1);
  });
  // With the keyboard: a reference in focus shows its box, Tab goes into it, Escape goes back to the reference.
  document.addEventListener("focusin", function (event) {
    if (!quiet && event.target.matches && event.target.matches("a.ref:focus-visible")) later(function () { show(event.target); }, 300);
  });
  document.addEventListener("focusout", function (event) {
    if (event.target.matches && event.target.matches("a.ref")) leave(event.relatedTarget ? levelOf(event.relatedTarget) : levelOf(event.target));
  });
  document.addEventListener("keydown", function (event) {
    var last = boxes[boxes.length - 1], active = document.activeElement;
    if (event.key === "Escape") { // also a box that is about to open
      close(Math.max(0, boxes.length - 1));
      if (last) giveBack(last.link);
    } else if (!last) {
      return;
    } else if (event.key === "Tab" && !event.shiftKey && active === last.link) {
      event.preventDefault();
      held = boxes.length;
      last.box.querySelector("a, button.close").focus();
    }
  });

  // A page that the browser kept and shows again: nothing open over it, and the choices made since on another page.
  window.addEventListener("pageshow", function (event) {
    if (!event.persisted) return;
    close(0);
    if (menu) showMenu(false);
    if (menu && sideHidden() !== (localStorage.getItem("kallenberg-menu") === "hidden")) showSide(sideHidden());
    if (entries.length) mark();
    var theme = localStorage.getItem("theme") || "system", choice = document.getElementById("color-theme-" + theme);
    if (choice) choice.checked = true;
    if (theme === "system") theme = window.matchMedia("(prefers-color-scheme: dark)").matches ? "dark" : "light";
    document.documentElement.setAttribute("data-theme", theme);
  });
})();
