// The search box of every page: results by number, title, usual name or words of the statement, then the notions
// of the glossary and the Lean names. It takes the place of the search of doc-gen4, whose pages load it under the
// same name and define SITE_ROOT.
(function () {
  "use strict";
  var FEW = { results: 8, notions: 3, names: 5 }, MANY = { results: 1000, notions: 50, names: 200 };
  var GREEK = { "α": "alpha", "β": "beta", "γ": "gamma", "δ": "delta", "ε": "epsilon", "λ": "lambda", "μ": "mu",
    "ν": "nu", "ξ": "xi", "π": "pi", "σ": "sigma", "τ": "tau", "φ": "phi", "ω": "omega" };
  // as `plain` of make_site.py
  function plain(text) {
    return text.normalize("NFKD").toLowerCase().replace(/[\u0300-\u036f]/g, "")
      .replace(/[\u03b1-\u03c9]/g, function (letter) { return GREEK[letter] || letter; })
      .replace(/[-\u2010\u2011'’$\\^_]/g, "")
      .replace(/[\s,;:()\[\]{}\u2013\u2014]+/g, " ").trim();
  }

  // The words of a query, each with the forms that count as the same: `semi-group` and `semigroup`, `Borel-Cantelli`
  // and `Borel–Cantelli`, `Skorokhod` and `Skorohod`. A form is a list of words that must all be there.
  function wordsOf(text, spellings) {
    return text.split(/[\s,;:()\[\]{}\u2013\u2014]+/).map(function (typed) {
      typed = typed.replace(/['’]s$/i, ""); // Itô's
      var word = plain(typed), forms = [[word]], pieces = plain(typed.replace(/[-\u2010\u2011]/g, " ")).split(" ");
      if (!word) return null;
      if (pieces.length > 1) forms.push(pieces);
      spellings.forEach(function (pair) { // [variant, form used here]
        if (word.length > 3 && pair[0].indexOf(word) === 0) forms.push([pair[1]]); // still typing
        if (word.length > 3 && word.indexOf(pair[0]) === 0) forms.push([pair[1] + word.slice(pair[0].length)]);
        if (pieces.length > 1 && pieces.indexOf(pair[0]) >= 0) forms.push(pieces.map(function (x) { return x === pair[0] ? pair[1] : x; }));
      });
      return forms;
    }).filter(Boolean);
  }
  // The place where the words are found: the best of `fields`, [text, score at the start of a word, score inside].
  function score(words, fields) {
    var total = 0;
    for (var i = 0; i < words.length; i++) {
      var best = Infinity;
      words[i].forEach(function (form) {
        var worst = Math.max.apply(null, form.map(function (word) {
          for (var k = 0; k < fields.length; k++) {
            if (fields[k][0].indexOf(" " + word) >= 0) return fields[k][1];
            if (fields[k][0].indexOf(word) >= 0) return fields[k][2];
          }
          return Infinity;
        }));
        best = Math.min(best, worst);
      });
      if (best === Infinity) return best;
      total += best;
    }
    return total;
  }
  function byScore(a, b) { return a.score - b.score || a.place - b.place; }

  // The results that have every word, the best first: number, title or usual name, statement, Lean names.
  function findResults(data, text, coverage) {
    var words = wordsOf(text, data.spellings), found = [];
    if (!words.length && !coverage) return found;
    var numbers = words.filter(function (forms) { return /^a?\d+\.\d+$/.test(forms[0][0]); });
    var others = words.filter(function (forms) { return numbers.indexOf(forms) < 0; });
    var whole = plain(text), chapter = words.length === 1 && /^(a\d|\d+)\.?$/.exec(words[0][0][0]);
    data.results.forEach(function (result, place) {
      if (coverage && result[3] !== coverage) return;
      var number = result[0].toLowerCase(), points = 0;
      if (chapter) {
        if (number.indexOf(chapter[1] + ".") !== 0) return;
      } else {
        if (!numbers.every(function (forms) { return number.indexOf(forms[0][0]) === 0; })) return;
        numbers.forEach(function (forms) { if (forms[0][0] !== number) points += 1; }); // the reader is still typing
        points += score(others, [[" " + plain(result[1]) + " " + result[5], 2, 3], [" " + plain(result[8]), 3, 5],
          [" " + result[6], 10, 12], [" " + result[7], 20, 20]]);
        if (result[8].split(", ").map(plain).indexOf(whole) >= 0) points = 0;
      }
      if (points === Infinity) return;
      var named = !chapter && result[8] && score(others, [[" " + plain(result[1]) + " " + result[5], 0, 0]]) === Infinity &&
        score(others, [[" " + plain(result[1]) + " " + result[5], 0, 0], [" " + plain(result[8]), 0, 0]]) < Infinity;
      found.push({ result: result, named: named, score: points, place: place });
    });
    return found.sort(byScore);
  }
  function findNotions(data, text) {
    var words = wordsOf(text, data.spellings);
    if (!words.length || /^[aA]?[\d.]+$/.test(text.trim())) return [];
    return data.notions.map(function (notion, place) {
      return { notion: notion, place: place, score: score(words, [[" " + notion[2], 1, 2]]) };
    }).filter(function (found) { return found.score < Infinity; }).sort(byScore);
  }

  // The declarations whose name has every word, those whose last part fits best first.
  function wantsNames(text) { return text.trim().length > 2 && !/^[aA]?[\d.]+$/.test(text.trim()); }
  function findNames(pages, text) {
    var words = text.toLowerCase().split(/\s+/).filter(Boolean), found = [];
    Object.keys(pages).forEach(function (page) {
      pages[page].forEach(function (name) {
        var lower = name.toLowerCase();
        if (!words.every(function (word) { return lower.indexOf(word) >= 0; })) return;
        var last = lower.slice(lower.lastIndexOf(".") + 1), word = words[words.length - 1], start = last.indexOf(word);
        var points = lower === word || last === word ? 0 : start === 0 ? 1 : start > 0 ? 2 : 3;
        if (page.indexOf("/Internal/") >= 0) points += 4;
        found.push({ name: name, page: page, score: points });
      });
    });
    return found.sort(function (a, b) {
      return a.score - b.score || a.name.length - b.name.length || (a.name < b.name ? -1 : 1);
    });
  }

  var files = {};
  function load(file) {
    if (!files[file]) {
      files[file] = fetch(SITE_ROOT + file).then(function (answer) {
        if (!answer.ok) throw new Error(file + ": " + answer.status);
        return answer.json();
      });
      files[file].catch(function () { delete files[file]; }); // the next letter tries again
    }
    return files[file];
  }

  var form = document.getElementById("search_form");
  if (!form) return;
  var input = form.querySelector("input[name=q]"), coverage = form.querySelector("select");
  var page = document.getElementById("search_results"), count = document.getElementById("search_count");
  var limit = page ? MANY : FEW, asked = 0, chosen = null, best = null, lines = 0, timer = 0;
  var data = null, stale = false; // stale: the lines shown are those of an earlier text
  form.setAttribute("action", SITE_ROOT + "search.html");
  input.setAttribute("autocomplete", "off");
  if (!input.getAttribute("placeholder")) input.setAttribute("placeholder", "7.5, Skorohod, coupling…");
  if (!input.getAttribute("aria-label")) input.setAttribute("aria-label", "Find a result, a notion or a Lean name");
  function make(tag, css, text) {
    var element = document.createElement(tag);
    if (css) element.className = css;
    if (text) element.textContent = text;
    return element;
  }
  var list = page || form.appendChild(make("div", "found"));
  if (!page) {
    list.id = "found";
    list.setAttribute("role", "listbox");
    list.setAttribute("aria-label", "Results of the search");
    input.setAttribute("role", "combobox");
    input.setAttribute("aria-autocomplete", "list");
    input.setAttribute("aria-controls", "found");
  }

  function line(css, text, address, more) {
    var item = make("div", "line"), link = make("a", css, text);
    link.setAttribute("href", SITE_ROOT + address);
    if (!page) {
      link.id = "found-" + ++lines;
      link.setAttribute("role", "option");
      link.setAttribute("tabindex", "-1");
    }
    item.appendChild(link);
    more.forEach(function (x) { if (x) item.appendChild(x); });
    return item;
  }
  function resultLine(found, labels) {
    var r = found.result; // on the page of the search, the pointer shows the statement
    return line(page ? "hit" : "", r[1] + " " + r[0], r[4] + "#" + r[0], [make("span", "topic", " " + r[2] + " "),
      make("span", "status " + r[3], labels[r[3]]), found.named ? make("span", "also", "also: " + r[8]) : null]);
  }
  function group(title, found, most, draw) {
    if (!found.length) return;
    var part = make("div", "group");
    part.setAttribute("role", "group");
    part.setAttribute("aria-label", title);
    part.appendChild(make("h3", "", title + (found.length > most ? ": " + most + " of " + found.length : "")));
    found.slice(0, most).forEach(function (x) { part.appendChild(draw(x)); });
    list.appendChild(part);
  }
  function say(text) {
    if (count) count.textContent += (count.textContent ? ". " : "") + text;
    else if (text) list.appendChild(make("p", "", text));
  }
  function open(shown) {
    list.hidden = !shown && !page;
    if (!page) input.setAttribute("aria-expanded", String(!!shown));
  }
  function clear() {
    list.textContent = "";
    chosen = best = null;
    stale = false;
    input.removeAttribute("aria-activedescendant");
    if (count) count.textContent = "";
    open(false);
  }
  function many(n, one, more) { return n + " " + (n === 1 ? one : more); }
  function search() {
    var text = input.value, status = coverage ? coverage.value : "", call = ++asked;
    if (page) {
      var query = [];
      if (text) query.push("q=" + encodeURIComponent(text));
      if (status) query.push("coverage=" + status);
      window.history.replaceState(null, "", window.location.pathname + (query.length ? "?" + query.join("&") : ""));
    }
    if (!text.trim() && !status) return clear();
    var named = !status && wantsNames(text);
    load("search.json").then(function (found) {
      data = found;
      if (call !== asked) return; // the reader has typed since
      var results = findResults(data, text, status), notions = status ? [] : findNotions(data, text);
      clear();
      if (results.length) best = results[0].result;
      group("Results", results, limit.results, function (x) { return resultLine(x, data.labels); });
      group("Notions", notions, limit.notions, function (x) {
        return line("", x.notion[0], "glossary.html#" + x.notion[1], []);
      });
      if (page) say(many(results.length, "result", "results") + (notions.length ? ", " + many(notions.length, "notion", "notions") : ""));
      var more = results.length > limit.results || notions.length > limit.notions, nothing = !results.length && !notions.length;
      if (!nothing || !named) finish(nothing, more, text);
      if (!named) return;
      load("names.json").then(function (pages) {
        if (call !== asked) return;
        var names = findNames(pages, text);
        group("Lean names", names, limit.names, function (x) {
          return line("name", x.name, x.page + "#" + encodeURIComponent(x.name), []);
        });
        finish(nothing && !names.length, more || names.length > limit.names, text);
      }).catch(function (error) {
        console.error(error);
        if (call !== asked) return;
        say("The Lean names could not be loaded.");
        open(true);
      });
    }).catch(function (error) {
      if (call !== asked) return;
      clear();
      say("The list of results could not be loaded.");
      open(true);
      console.error(error);
    });
  }
  function finish(nothing, more, text) {
    var all = list.querySelector(".all"); // it stays the last line
    if (nothing && !page) say("Nothing found.");
    else if (all) list.appendChild(all.parentNode);
    else if (more && !page) list.appendChild(line("all", "See all", "search.html?q=" + encodeURIComponent(text), []));
    open(true);
  }

  function choose(step) { // the arrows go through the list
    var links = list.querySelectorAll("a"), now = Array.prototype.indexOf.call(links, chosen);
    if (stale || !links.length) return;
    if (chosen) {
      chosen.classList.remove("selected");
      chosen.removeAttribute("aria-selected");
    }
    chosen = links[now < 0 ? (step > 0 ? 0 : links.length - 1) : (now + step + links.length) % links.length];
    chosen.classList.add("selected");
    chosen.setAttribute("aria-selected", "true");
    input.setAttribute("aria-activedescendant", chosen.id);
    chosen.scrollIntoView({ block: "nearest" });
  }
  function forget() { // a search under way no longer counts
    asked++;
    window.clearTimeout(timer);
  }
  input.addEventListener("input", function () {
    forget();
    if (chosen) chosen.classList.remove("selected");
    chosen = best = null;
    stale = true;
    input.removeAttribute("aria-activedescendant");
    timer = window.setTimeout(search, 90);
  });
  if (coverage) coverage.addEventListener("change", search);
  form.addEventListener("submit", function (event) {
    // the chosen line, or the result with this number; otherwise the page of the search
    if (stale && data) best = (findResults(data, input.value, "")[0] || { result: null }).result;
    var exact = best && best[0].toLowerCase() === input.value.trim().toLowerCase();
    if (page || chosen || exact) event.preventDefault();
    if (chosen || exact) window.location.href = chosen ? chosen.getAttribute("href") : SITE_ROOT + best[4] + "#" + best[0];
    if (!page && (chosen || exact)) {
      forget();
      clear();
    }
  });
  document.addEventListener("keydown", function (event) { // `/` goes to the box, as on many sites
    var at = document.activeElement;
    if (event.key !== "/" || event.ctrlKey || event.metaKey || event.altKey || (at && /^(?:INPUT|TEXTAREA|SELECT)$/.test(at.tagName))) return;
    event.preventDefault();
    input.focus();
  });
  if (page) {
    var given = new URLSearchParams(window.location.search);
    input.value = given.get("q") || "";
    if (coverage) coverage.value = given.get("coverage") || "";
    search();
    return;
  }
  open(false);
  input.addEventListener("focus", function () { // ready before the first letter
    load("search.json");
    if (input.value) search();
  });
  input.addEventListener("keydown", function (event) {
    if (event.key === "ArrowDown" || event.key === "ArrowUp") {
      event.preventDefault();
      choose(event.key === "ArrowDown" ? 1 : -1);
    } else if (event.key === "Escape") {
      forget();
      clear();
    }
  });
  function away(target) {
    if (!target || form.contains(target)) return;
    forget();
    clear();
  }
  window.addEventListener("pageshow", function (event) { if (event.persisted) away(document.body); });
  document.addEventListener("click", function (event) { away(event.target); });
  form.addEventListener("focusout", function (event) { away(event.relatedTarget); });
})();
